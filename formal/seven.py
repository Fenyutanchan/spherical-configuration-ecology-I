"""Pinned seven-point result. Restore the verified Linux artifact or build from pinned source."""
from pathlib import Path
import hashlib, os, subprocess, sys, tarfile, urllib.request, zipfile, shutil
from external.check_sources import INPUTS

ROOT=Path(__file__).resolve().parent
ZIP_SHA='b9aeb36d3681eeb4cae62fcafbd619cc788b2c06fcce8b369fb83574ec05ff62'
ARCHIVE=ROOT.parent/'logs/archives/seven-50303343572.zip'
def fetch():
    if not ARCHIVE.exists():
        ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
        with ARCHIVE.with_suffix('.part').open('wb') as f:
            subprocess.run(['gh','api','repos/Phat-137/spherical-configuration-ecology-I/actions/artifacts/17231200755/zip'],stdout=f,check=True)
        if hashlib.sha256(ARCHIVE.with_suffix('.part').read_bytes()).hexdigest()!=ZIP_SHA:
            raise ValueError('Unexpected seven-point archive')
        ARCHIVE.with_suffix('.part').replace(ARCHIVE)

def install(cache,env,required):
    url,digest=INPUTS[0]
    pinned=all(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==sha for name,sha in [
        ('lean-toolchain','582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a'),
        ('lake-manifest.json','9d7eda66a858931fe89985219ccc8f30392d515e418f2dc4c23851835c7b6bdb'),
    ]) and digest=='6545e982abaeb4cae0a906c74ca51cc502621aa2a05783bb8da35d96493cc9ce'
    dst=cache/'ThomsonN7/Solution.olean'
    stamp=dst.with_suffix('.sha256')
    key=hashlib.sha256(bytes.fromhex(digest)+(ROOT/'lean-toolchain').read_bytes()+(ROOT/'lake-manifest.json').read_bytes()).hexdigest()
    if dst.is_file() and stamp.exists() and stamp.read_text()==key:return key
    dst.parent.mkdir(exist_ok=True,parents=True)
    stamp.unlink(missing_ok=True)
    if pinned and ARCHIVE.exists() and sys.platform=='linux':
        if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()!=ZIP_SHA:raise ValueError('Bad upstream archive')
        with zipfile.ZipFile(ARCHIVE) as z, z.open('seven.tar') as f, tarfile.open(fileobj=f,mode='r|') as t:
            for item in t:
                if item.name=='ThomsonN7/Solution.olean' and item.isfile():
                    with dst.open('wb') as out:shutil.copyfileobj(t.extractfile(item),out)
                    break
            else:raise ValueError('Missing Solution.olean')
        print('Restored ThomsonN7.Solution from run 50303343572')
    else:
        if required:raise SystemExit('Restore the approved seven-point archive before assembling')
        src=dst.with_suffix('.lean')
        data=urllib.request.urlopen(url,timeout=120).read()
        if hashlib.sha256(data).hexdigest()!=digest:raise ValueError('Changed seven-point source')
        src.write_bytes(data)
        subprocess.run(['lean','-j1','-DmaxHeartbeats=10000000','-o',str(dst.resolve()),'ThomsonN7/Solution.lean'],cwd=cache,env=env,check=True,timeout=18800)
    stamp.write_text(key)
    return key

if __name__=='__main__':fetch()
