/* Control words: run the ant on random backgrounds that are invariant under v=(a,b), and print every
 * eventual turn word of period <= PM whose drift is +-v.  usage: planted a b tries PM seed (a != 0) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define S 4096
#define N 6000
static unsigned char g[S][S],w[N];static uint32_t stamp[S][S];static int X[N],Y[N];
static uint64_t mix(uint64_t h){h^=h>>31;h*=0x9E3779B97F4A7C15ull;h^=h>>29;h*=0xBF58476D1CE4E5B9ull;return h^h>>32;}
int main(int c,char**v){if(c<6)return 2;int a=atoi(v[1]),b=atoi(v[2]),tries=atoi(v[3]),PM=atoi(v[4]);uint64_t seed=mix(atoi(v[5])+77);
 static const int DX[4]={1,0,-1,0},DY[4]={0,1,0,-1};
 for(int t=1;t<=tries;t++){seed=mix(seed+t);unsigned dens=1+seed%9;int x=S/2,y=S/2,h=0,n=0;
  for(;n<N;n++){X[n]=x;Y[n]=y;
   if(stamp[x][y]!=(uint32_t)t){stamp[x][y]=t;int q=x/a;q-=(x%a!=0&&((x<0)!=(a<0)));uint64_t k=mix(seed^((uint64_t)(uint32_t)(x-q*a)<<32|(uint32_t)(y-q*b)));g[x][y]=k%10<dens;}
   int B=g[x][y];g[x][y]=!B;w[n]=B;h=(h+(B?1:3))&3;x+=DX[h];y+=DY[h];if(x<4||y<4||x>S-5||y>S-5)break;}
  if(n<N)continue;
  for(int P=2;P<=PM;P+=2){int ok=1;for(int i=N/2;i<N&&ok;i++)if(w[i]!=w[i-P])ok=0;if(!ok)continue;
   int dx=X[N-1]-X[N-1-P],dy=Y[N-1]-Y[N-1-P];
   if((dx==a&&dy==b)||(dx==-a&&dy==-b)){for(int i=0;i<P;i++)putchar('0'+w[N-P+i]);printf(" %d %d %d\n",P,dx,dy);}break;}}
 return 0;}
