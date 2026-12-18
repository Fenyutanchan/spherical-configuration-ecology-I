from pathlib import Path
src=Path('../../../论文全文/cert/mirror')
s=(src/'four/global.cpp').read_text().replace('#include "../angular.hpp"',(src/'angular.hpp').read_text().replace('#include "comparison.hpp"',(src/'comparison.hpp').read_text()))
s=s.replace(' int k=compare(dc,r,1.4);',' int k=5;')
s=s.replace('if(k>0){cnt[k]++;return true;}','if(k>0){cnt[k]++;if(k==5||k==6){for(double d:c)out.write((char*)&d,8);for(double d:r)out.write((char*)&d,8);}return true;}')
s=s.replace('bool visit(B c','ofstream out("root.bin",ios::binary);bool visit(B c')
Path('prep.cpp').write_text(s)
