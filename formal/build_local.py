"""Build selected modules against pinned packages. One cache per project, no network."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys
HERE = Path(__file__).resolve().parent
REQUIRED = set()  # Restored proofs must never fall back to compilation.
CACHE = HERE / ".crowd-cache"
manifest = json.loads((HERE/'lake-manifest.json').read_text(encoding='utf8'))
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import time
def run_lean(lean_args, env):
    rc = subprocess.run(["lean","-j1",*lean_args], cwd=HERE, env=env,timeout=int(os.environ.get('SPHERE_TIMEOUT','1800')))
    if rc.returncode: raise SystemExit(rc.returncode)
def environment():
    paths = [str(CACHE)]
    ws=HERE
    v=(HERE/'lean-toolchain').read_text().strip().split(':v')[-1]
    if 'version '+v+',' not in subprocess.check_output(['lean','--version'],cwd=HERE,text=True):
        raise SystemExit('Lean version mismatch')
    for pkg in manifest["packages"]:
        root=ws/'.lake/packages'/pkg["name"]
        if not (root/'.git').exists(): raise SystemExit('Missing '+pkg['name']+'. Run python bootstrap.py in formal/.')
        if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"], text=True).strip()!=pkg["rev"]:
            raise SystemExit("Wrong revision: "+pkg["name"])
        paths.append(str(root/'.lake/build/lib/lean'))
    return dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
def compile_modules(names, env=None, force=False):
    env=env or environment()
    done={}
    graph={}
    def visit(mod):
        if mod in graph:return
        if not re.fullmatch(r'[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*',mod): raise SystemExit('Bad module '+mod)
        src=HERE/(mod.replace('.','/')+'.lean')
        graph[mod]=re.findall(r'(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+(Sphere[\w.]*)',src.read_text(encoding='utf-8-sig'))
        for m in graph[mod]:visit(m)
    for mod in names:visit(mod)
    if {'SphereProofs.M637','SphereProofs.M638'} & graph.keys():
        import seven
        seven.install(CACHE,env,REQUIRED)
    order=TopologicalSorter(graph)
    order.prepare()
    def build(mod):
        rel=Path(*mod.split('.'))
        src=HERE / rel.with_suffix('.lean')
        out=CACHE / rel.with_suffix('.olean')
        stamp=out.with_suffix('.sha256')
        deps=graph[mod]
        key=hashlib.sha256(src.read_bytes()+(HERE/'lean-toolchain').read_bytes()+(HERE/'lake-manifest.json').read_bytes())
        for dep in deps: key.update(done[dep].encode())
        sig=key.hexdigest()
        if force or not(out.exists() and stamp.exists() and stamp.read_text()==sig):
            if mod in REQUIRED:
                raise SystemExit("Missing or incompatible reviewed module: "+mod)
            out.parent.mkdir(exist_ok=True,parents=True)
            print("Compiling",mod,flush=True)
            start=time.monotonic()
            stamp.unlink(missing_ok=True)
            run_lean(["-o",str(out),str(src.relative_to(HERE))], env)
            stamp.write_text(sig)
            print("Built",mod,round(time.monotonic()-start,2),"s",flush=True)
        done[mod]=sig
        return sig
    with ThreadPoolExecutor(max_workers=int(os.environ.get('SPHERE_JOBS','2'))) as pool:
        jobs={}
        while order.is_active():
            for mod in order.get_ready():jobs[pool.submit(build,mod)]=mod
            for job in wait(jobs,return_when=FIRST_COMPLETED).done:
                mod=jobs.pop(job)
                done[mod]=job.result()
                order.done(mod)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("modules",nargs="+")
    p.add_argument("--force",action="store_true")
    args=p.parse_args()
    compile_modules(args.modules,force=args.force)
