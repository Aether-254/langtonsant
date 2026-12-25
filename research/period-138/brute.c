/* Independent control: all turn words of length P (up to rotation), straight from the definition.
 * usage: brute P free   ("free" 1 drops "first read is white").  Prints "W dx dy word". */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){int P=atoi(v[1]),fr=atoi(v[2]);
 static const int DX[4]={1,0,-1,0},DY[4]={0,1,0,-1};uint64_t mask=(1ull<<P)-1;
 for(uint64_t m=0;m<(1ull<<P);m++){if((P-2*__builtin_popcountll(m))&3)continue; /* heading must return */
  int ok=1;for(int s=1;s<P&&ok;s++){uint64_t r=((m>>s)|(m<<(P-s)))&mask;if(r<m)ok=0;}if(!ok)continue;
  int x[64],y[64],h=0,X=0,Y=0;for(int i=0;i<P;i++){x[i]=X;y[i]=Y;h=(h+((m>>i&1)?1:3))&3;X+=DX[h];Y+=DY[h];}
  if(!X&&!Y)continue;
  for(int i=0;i<P&&ok;i++){long best=-1000000;int bk=-1; /* latest earlier visit to this cell */
   for(int j=0;j<P;j++){int ex=x[i]-x[j],ey=y[i]-y[j];if(ex*Y!=ey*X)continue;int q=X?ex/X:ey/Y;if(q*X!=ex||q*Y!=ey)continue;
     long t=(long)q*P+j;if(t<i&&t>best){best=t;bk=j;}}
   if(bk<0){if(!fr&&(m>>i&1))ok=0;}else if((((m>>i)^(m>>bk))&1)==0)ok=0;}
  if(!ok)continue;
  for(int k=0,a=X,b=Y;k<4;k++){int n=-b,q=a;a=n;b=q;if(a>X||(a==X&&b>Y)){X=a;Y=b;}}
  printf("W %d %d ",X,Y);for(int i=0;i<P;i++)putchar('0'+(m>>i&1));puts("");}
 return 0;}
