"""Download and check the M733 compact witnesses."""
from pathlib import Path
import hashlib,lzma,sys,urllib.request
url='https://github.com/Phat-137/spherical-configuration-ecology-I/releases/download/compact-mirror-v1/C733-000.xz'
with urllib.request.urlopen(url) as r:
    data=r.read()
if hashlib.sha256(data).hexdigest()!='3d6e2d04417d514534b334c7a2697159f728cdb4071c7fc0dd04c63c69675ca5':
    raise ValueError('archive SHA-256')
buf=lzma.decompress(data)
if hashlib.sha256(buf).hexdigest()!='6c58c8c2b13a1eca9114285bb26e9433d63d651ea87a032cb9c20b48326dc576':
    raise ValueError('payload SHA-256')
with Path(sys.argv[1]).open('xb') as f:
    f.write(buf)
