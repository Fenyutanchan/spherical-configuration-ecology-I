"""Construct exact upper bounds for both endpoint tables; no floating-point roots."""
from pathlib import Path
import lzma,sys
path=Path('grid.xz')
make=sys.argv[1]=='make'
data=bytearray() if make else lzma.decompress(path.read_bytes())
pos=0
for j in range(17,70):
    u,d=(1,3) if j==69 else (265+j,1000)
    t0,t1=2,4
    for n in range(1,65):
        if n>1:t0,t1=t1,4*t1-2*t0
        if n<5:continue
        # Y times (8d)^n. t1=(2+sqrt(2))^n+(2-sqrt(2))^n
        y=8*((6*(d+u))**n+(3*(d-u))**n*t1)+4*(12*u)**n
        for a in range(5,n+1):
            top=y*((d+u)<<44)**a
            bot=(6*(d+u))**n*d**a
            if make:
                lo,hi=0,1<<46
                while lo+1<hi:
                    mid=(lo+hi)//2
                    if mid**a*bot>=top:hi=mid
                    else:lo=mid
                data.extend(hi.to_bytes(6,'little'))
            v=int.from_bytes(data[pos:pos+6],'little')
            assert (v-1)**a*bot<top<=v**a*bot
            pos+=6
assert pos==len(data)
if make:path.write_bytes(lzma.compress(data))
Path(sys.argv[2]).write_bytes(data)
print(pos//6,'exact grid bounds')
