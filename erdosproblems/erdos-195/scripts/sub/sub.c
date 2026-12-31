// Substitution listings for Erdos 195: start = order of |x|<8; shell k+1 = concat over x in shell k of
// block(x) = [ sign(x)*(8|x| + pi_{sign}[r]) for r=0..7 ]. Check monotone 4AP-freeness up to |x| < 8^D.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 70000
int perms[40320][8], np=0;
int seq[MAXN], len, pos[2*MAXN+1], OFF=MAXN;
int free4(int *a,int m){ // is sequence a[0..m) (distinct ints) monotone-4AP-free?
  static int ps[4096]; int o=2048; for(int i=0;i<m;i++) ps[a[i]+o]=i+1;
  int bad=0;
  for(int i=0;i<m&&!bad;i++) for(int j=i+1;j<m;j++){int A=a[i],B=a[j],C=2*B-A,D=3*B-2*A;
    if(C+o<0||C+o>=4096||D+o<0||D+o>=4096) continue; int pc=ps[C+o],pd=ps[D+o]; if(pc>j+1&&pd>pc){bad=1;break;}}
  for(int i=0;i<m;i++) ps[a[i]+o]=0; return !bad;}
void gen(int*p, int *base,int nb,int D,int*pp,int*pm){
  len=0; for(int i=0;i<nb;i++) seq[len++]=base[i];
  int start=1; // shell elements start after 0
  int L=8;
  for(int d=1; d<D; d++){ int end=len;
    for(int i=start;i<end;i++){int x=seq[i]; int s=x>0?1:-1; int ax=abs(x); int *pi = s>0?pp:pm;
      for(int r=0;r<8;r++) seq[len++]= s*(8*ax+pi[r]); }
    start=end; L*=8; }
}
int check(){ // full monotone 4AP check
  for(int i=0;i<len;i++) pos[seq[i]+OFF]=i;
  for(int i=0;i<len;i++) for(int j=i+1;j<len;j++){ int A=seq[i],B=seq[j]; long C=2L*B-A, D=3L*B-2L*A;
    if(C<=-OFF||C>=OFF||D<=-OFF||D>=OFF) continue; int c=C+OFF,d=D+OFF;
    int lim = 1; // is C,D within generated range?
    (void)lim;
    if(abs((int)C)>=8*0+ (int)1e9) continue;
    int pc=pos[c], pd=pos[d]; if(pc<0||pd<0) continue; if(pc>j && pd>pc) return 0; }
  return 1;}
int main(int argc,char**argv){
  int base[15]={0,7,4,-2,5,-7,6,-5,-6,-1,-3,2,-4,1,3}; int D=atoi(argv[1]);
  int a[8]={0,1,2,3,4,5,6,7};
  // enumerate perms of 0..7 that are 4AP-free as sequences
  int c[8]={0}; int cnt=0;
  // Heap's algorithm
  int b[8]; memcpy(b,a,sizeof a);
  if(free4(b,8)) memcpy(perms[np++],b,sizeof b);
  int i=0; while(i<8){ if(c[i]<i){ if(i%2==0){int t=b[0];b[0]=b[i];b[i]=t;} else {int t=b[c[i]];b[c[i]]=b[i];b[i]=t;}
      if(free4(b,8)) memcpy(perms[np++],b,sizeof b); c[i]++; i=0;} else {c[i]=0;i++;} }
  fprintf(stderr,"4AP-free perms of 0..7: %d\n",np);
  for(int k=0;k<2*MAXN+1;k++) pos[k]=-1;
  long tested=0, good2=0;
  for(int x=0;x<np;x++) for(int y=0;y<np;y++){
    gen(NULL,base,15,2,perms[x],perms[y]);
    for(int k=0;k<len;k++) pos[seq[k]+OFF]=k;
    int ok=check(); for(int k=0;k<len;k++) pos[seq[k]+OFF]=-1; tested++;
    if(!ok) continue; good2++;
    gen(NULL,base,15,D,perms[x],perms[y]); for(int k=0;k<len;k++) pos[seq[k]+OFF]=k;
    int ok3=check(); for(int k=0;k<len;k++) pos[seq[k]+OFF]=-1;
    if(ok3){ printf("FOUND D=%d pi+=",D); for(int r=0;r<8;r++) printf("%d",perms[x][r]); printf(" pi-="); for(int r=0;r<8;r++) printf("%d",perms[y][r]); printf("\n"); fflush(stdout);} }
  fprintf(stderr,"tested %ld, 4AP-free at depth 2: %ld\n",tested,good2);
}
