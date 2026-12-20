"""Run inside a generated flat Lean tree with LEAN_PATH already configured."""
import concurrent.futures as cf
import fcntl, graphlib, json, os, subprocess, time
from pathlib import Path

def run(workers):
    lock = open('.queue.lock', 'a')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    deps = {}
    for src in Path('.').glob('*.lean'):
        imports = []
        with src.open() as stream:
            for line in stream:
                line = line.strip().removeprefix('public ').removeprefix('meta ')
                if line.startswith('import '):
                    name = line.split()[1]
                    if name.split('.')[0] not in ('Mathlib','Init','Lean'):
                        if name not in imports:
                            imports.append(name)
                if line.startswith('@[expose] public section'):
                    break
        deps[src.stem] = imports
    if 'RegistrationChecks' in deps:
        deps['RegistrationChecks'] = sorted(set(deps)-{'RegistrationChecks'})
    missing = {d for ds in deps.values() for d in ds} - deps.keys()
    if missing:
        raise ValueError(f'Unknown dependencies: {sorted(missing)[:10]}')
    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    done, failed, retry, running, pending = set(), {}, {}, {}, []
    def report():
        state = dict(total=len(deps), passed=len(done), failed=failed,
                     retry=retry, running=list(running.values()), ready=len(pending),
                     updated=time.time())
        if not running and not pending and not retry:
            state['blocked'] = sorted(deps.keys()-done-failed.keys())
        tmp = Path('.queue.tmp')
        tmp.write_text(json.dumps(state))
        tmp.replace('.queue.json')
    def current(name):
        obj = Path(name+'.olean')
        inputs = [Path(name+'.lean')] + [Path(d+'.olean') for d in deps[name]]
        stamp = max(p.stat().st_mtime_ns for p in inputs)
        dirty = Path(name+'.building')
        if not dirty.exists() and obj.exists() and obj.stat().st_mtime_ns > stamp:
            return True
        return False
    def build(name, attempt):
        obj = Path(name+'.olean')
        inputs = [Path(name+'.lean')] + [Path(d+'.olean') for d in deps[name]]
        stamp = max(p.stat().st_mtime_ns for p in inputs)
        dirty = Path(name+'.building')
        dirty.touch()
        log = Path(name+'.log')
        if attempt and log.exists():
            log.replace(name+'.previous.log')
        with log.open('w') as out:
            result = subprocess.run(['timeout','-k','15',str(240*(attempt+1)),
                                     'lean','-j1','-o',str(obj),name+'.lean'],
                                    stdout=out, stderr=out)
        code = result.returncode
        if not code:
            if not obj.exists() or max(p.stat().st_mtime_ns for p in inputs)!=stamp:
                code = 75
            else:
                dirty.unlink()
        if code:
            obj.unlink(missing_ok=True)
        print(name,code,flush=True)
        return code
    # Validate all reusable objects in dependency order before assigning work.
    # Leave stale roots open so their descendants cannot reuse an old import.
    while ready := graph.get_ready():
        for name in ready:
            if current(name):
                done.add(name)
                graph.done(name)
            else:
                pending.append(name)
    attempts = {}
    last = 0
    with cf.ThreadPoolExecutor(workers) as pool:
        while True:
            pending.extend(graph.get_ready())
            while pending and len(running)<workers:
                name=pending.pop()
                running[pool.submit(build,name,0)]=name
            if not running and retry:
                name,attempt=retry.popitem()
                running[pool.submit(build,name,attempt)]=name
            if not running:
                break
            if time.monotonic()-last >= 5:
                report()
                last=time.monotonic()
            finished,_=cf.wait(running,timeout=5,return_when=cf.FIRST_COMPLETED)
            for job in finished:
                name=running.pop(job)
                code=job.result()
                if not code:
                    done.add(name)
                    graph.done(name)
                elif code in (-9,-15,124,137,143,75) and attempts.get(name,0)<2:
                    attempts[name]=attempts.get(name,0)+1
                    retry[name]=attempts[name]
                else:
                    failed[name]=code
    report()
    print('Passed',len(done),'failed',len(failed),'blocked',len(deps)-len(done)-len(failed),flush=True)
    return int(len(done)!=len(deps))

if __name__ == '__main__':
    if not Path('V14AllOptimalPairs.lean').is_file():
        raise SystemExit('Run in a generated registration copy')
    jobs = int(os.environ.get("LEAN_QUEUE_JOBS", "2"))
    if jobs < 1:
        raise SystemExit("LEAN_QUEUE_JOBS must be positive")
    raise SystemExit(run(jobs))
