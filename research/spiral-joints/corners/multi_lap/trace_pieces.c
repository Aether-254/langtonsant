// Plain simulator: every piece between runs of at least three V, with time, position and heading.
// gcc -O2 trace_pieces.c -o trace_pieces && ./trace_pieces boards/mover_62_134.txt 100000000 0
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 24000
static unsigned char *g; 
static const char*V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
int main(int c,char**v){long T=atol(v[2]);long from=atol(v[3]);g=calloc((long)N*N,1);FILE*f=fopen(v[1],"r");int r0,c0,h;if(fscanf(f,"%d %d %d\n",&r0,&c0,&h)!=3)return 1;
 char*l=0;size_t n=0;int r=0;long blk=0;while(getline(&l,&n,f)>0){for(int i=0;l[i];i++)if(l[i]=='X'){g[(long)(r+N/2)*N+i+N/2]=1;blk++;}r++;}
 long x=c0+N/2,y=r0+N/2;int dx[]={0,1,0,-1},dy[]={-1,0,1,0};char*w=malloc(T+1);int*px=malloc(4*T),*py=malloc(4*T);char*hh=malloc(T);long t=0;
 for(;t<T;t++){if(x<2||y<2||x>N-3||y>N-3)break;long p=y*N+x;px[t]=x-N/2;py[t]=N/2-y;hh[t]=h;if(g[p]){g[p]=0;h=(h+3)&3;w[t]='L';}else{g[p]=1;h=(h+1)&3;w[t]='R';}x+=dx[h];y+=dy[h];}
 long T2=t;printf("black %ld ran %ld last104 %s\n",blk,T2,memcmp(w+T2-60000,w+T2-59896,59896)?"no":"HIGHWAY");
 long lastend=-1,i=0;long lastrun=0;while(i<T2-96){int k=0;while(i+32*(k+1)<=T2&&!memcmp(w+i+32*k,V,32))k++;if(k>=3){if(lastend>=from)printf("t=%ld run_before=%ld piece=%ld at(%d,%d,h%d) to(%d,%d,h%d)\n",lastend,lastrun,i-lastend,px[lastend],py[lastend],hh[lastend],px[i],py[i],hh[i]);lastend=i+32L*k;lastrun=k;i=lastend;}else i++;}
}
