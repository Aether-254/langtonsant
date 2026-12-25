# all cyclic turn words of length P on any periodic background, from the definition only (own code, no search tricks).
# prints: |dx| |dy| orientation-normalised drift (a,-b), number of cyclic words. 2^P words, so P <= 20.
import sys,subprocess,os
C=r'''
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int c,char**v){int n=atoi(v[1]);for(unsigned w=0;w<(1u<<n);w++){unsigned M=(1u<<n)-1;int ok=1;
 for(int i=1;i<n&&ok;i++){unsigned r=((w<<i)|(w>>(n-i)))&M;if(r<w)ok=0;} if(!ok)continue; /* least rotation; powers of shorter words are kept */
 int x=0,y=0,d=0,X[64],Y[64];for(int i=0;i<n;i++){X[i]=x;Y[i]=y;d=(d+((w>>(n-1-i)&1)?1:3))&3;x+=(d==0)-(d==2);y+=(d==3)-(d==1);}
 if(d||(!x&&!y))continue; 
 for(int i=0;i<n&&ok;i++){/* next later visit of the plane cell of visit i */int bt=1<<30,bc=0;
  for(int j=0;j<n;j++){int ex=X[i]-X[j],ey=Y[i]-Y[j];int s=x?ex/x:ey/y;if(ex==s*x&&ey==s*y){int t=j+s*n;if(t>i&&t<bt)bt=t,bc=w>>(n-1-j)&1;}}
  if(bt<(1<<30)&&bc==(int)(w>>(n-1-i)&1))ok=0;}
 if(!ok)continue;
 int a=x,b=y;while(!(a>=0&&b<0)){int t=a;a=b;b=-t;} printf("%d %d ",a,-b);for(int i=0;i<n;i++)putchar((w>>(n-1-i)&1)?'R':'L');puts("");}}
'''
def words(P,d):
    s=os.path.join(d,'mybrute.c')
    if not os.path.exists(d+'/mybrute'):
        open(s,'w').write(C); subprocess.check_call(['gcc','-O3','-march=native','-o',d+'/mybrute',s])
    r={}
    for l in subprocess.check_output([d+'/mybrute',str(P)],text=True).split('\n'):
        if l: a,b,w=l.split(); r.setdefault((int(a),int(b)),set()).add(min(w[i:]+w[:i] for i in range(P)))
    return r
if __name__=='__main__':
    P=int(sys.argv[1]); d=sys.argv[2]
    for k,v in sorted(words(P,d).items()): print(P,k,len(v))
