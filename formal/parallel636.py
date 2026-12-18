from pathlib import Path
import os,sys,re,hashlib,json,tarfile
import build_local as build
from accept import inspect_proof
from make_tasks import parse

root=Path("SphereWork/M636")
prefix="SphereWork.M636."
cache=build.CACHE
def group(i):
    return f"ReplayGroup{i:03}"
def check():
    inspect_proof(parse()[0]["M636"])
    paths=set()
    for i in range(144):
        src=(root/(group(i)+".lean")).read_text()
        ps=re.findall(r'^m636_materialize "([01]+)"$',src,re.M)
        assert ps and not paths.intersection(ps) and len(set(ps))==len(ps)
        paths.update(ps)
    key="00100000100111101011"
    assert key not in paths
    assert re.findall(r'^m636_materialize "([01]+)"$',(root/"ReplaySeedLeaves.lean").read_text(),re.M)==[key+"0",key+"1"]
    paths.add(key)
    for k in re.findall(r'^m636_join "([01]*)"$',(root/"ReplayBatched.lean").read_text(),re.M):
        paths.remove(k+"0")
        paths.remove(k+"1")
        assert k not in paths
        paths.add(k)
    assert paths=={""}
    print("Coverage OK: 144 batches and seed, joined to root")
def package(name,files):
    with tarfile.open(name+".tar","w") as tar:
        for f in files:
            tar.add(f,arcname=f.relative_to(cache))
def restore(name):
    with tarfile.open(name+".tar") as tar:
        tar.extractall(cache,filter="data")
    for f in cache.rglob("*.sha256"):
        build.REQUIRED.add(".".join(f.relative_to(cache).with_suffix("").parts))
check()
mode=sys.argv[1]
if mode=="prepare":
    build.compile_modules([prefix+"ReplaySeed",prefix+"Complete"])
    package("common",[f for f in cache.rglob("*") if f.is_file()])
elif mode=="batch":
    i=int(sys.argv[2])
    restore("common")
    build.compile_modules([prefix+group(i)])
    package("batch-"+str(i),list((cache/root).glob(group(i)+".*")))
elif mode=="join":
    restore("common")
    for i in range(144):
        if not Path(f"batch-{i}.tar").exists():sys.exit("Missing batch "+str(i))
        with tarfile.open(f"batch-{i}.tar") as tar:
            tar.extractall(cache,filter="data")
        build.REQUIRED.add(prefix+group(i))
    import accept
    accept.batch(parse()[0],["M636"],build.environment())
    package("final",[f for f in cache.rglob("*") if f.is_file() and not f.stem.startswith("ReplayGroup")])
