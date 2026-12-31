// Residue-major substitution: shell k+1 = concat over r in pi order of [sign(x)(8|x|+r) for x in shell_k order (reversed if flag[r])].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 70000
int seq[MAXN],len,pos[2*MAXN+1],OFF=MAXN;
int check(){ for(int i=0;i<len;i++) pos[seq[i]+OFF]=i; int ok=1;
  for(int i=0;i<len&&ok;i++) for(int j=i+1;j<len;j++){int A=seq[i],B=seq[j]; long C=2L*B-A,D=3L*B-2L*A;
    if(C<=-OFF||C>=OFF||D<=-OFF||D>=OFF) continue; int pc=pos[C+OFF],pd=pos[D+OFF]; if(pc>j&&pd>pc){ok=0;break;}}
  for(int i=0;i<len;i++) pos[seq[i]+OFF]=-1; return ok;}
int base[15]={0,7,4,-2,5,-7,6,-5,-6,-1,-3,2,-4,1,3};
void gen(int D,int*pi,int fl){ len=0; for(int i=0;i<15;i++) seq[len++]=base[i]; int st=1;
  for(int d=1;d<D;d++){int en=len; for(int k=0;k<8;k++){int r=pi[k]; if(fl>>r&1){for(int i=en-1;i>=st;i--){int x=seq[i];seq[len++]=(x>0?1:-1)*(8*abs(x)+r);}}
      else for(int i=st;i<en;i++){int x=seq[i];seq[len++]=(x>0?1:-1)*(8*abs(x)+r);}} st=en;}}
int main(int argc,char**argv){ int D=atoi(argv[1]); for(int k=0;k<2*MAXN+1;k++) pos[k]=-1;
  if(argc>2){ // read base from file (|x|<8 order, 15 numbers)
    FILE*f=fopen(argv[2],"r"); for(int i=0;i<15;i++) fscanf(f,"%d",&base[i]); fclose(f);}
  int pi[8]={0,1,2,3,4,5,6,7},c[8]={0}; long t=0,g2=0;
  #define TRY for(int fl=0;fl<256;fl++){gen(2,pi,fl);t++; if(!check()) continue; g2++; gen(D,pi,fl); if(check()){printf("FOUND D=%d pi=",D);for(int q=0;q<8;q++)printf("%d",pi[q]);printf(" fl=%d\n",fl);fflush(stdout);}}
  TRY
  int i=0; while(i<8){ if(c[i]<i){ if(i%2==0){int x=pi[0];pi[0]=pi[i];pi[i]=x;} else {int x=pi[c[i]];pi[c[i]]=pi[i];pi[i]=x;} TRY c[i]++; i=0;} else {c[i]=0;i++;} }
  fprintf(stderr,"tested %ld, ok at depth2 %ld\n",t,g2);}
