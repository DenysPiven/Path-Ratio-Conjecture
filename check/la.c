// Reads trees: line "n u1 v1 u2 v2 ...". Prints "Dmin Dmax" per tree via subset DP.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void){
  int n;
  static int adj[32];
  int *cut=NULL,*fmin=NULL,*fmax=NULL; int cap=0;
  while(scanf("%d",&n)==1){ int m; scanf("%d",&m);
    memset(adj,0,sizeof adj);
    for(int i=0;i<m;i++){int u,v;scanf("%d %d",&u,&v);adj[u]|=1<<v;adj[v]|=1<<u;}
    int N=1<<n;
    if(N>cap){cap=N;cut=realloc(cut,N*sizeof(int));fmin=realloc(fmin,N*sizeof(int));fmax=realloc(fmax,N*sizeof(int));}
    cut[0]=0;fmin[0]=0;fmax[0]=0;
    for(int S=1;S<N;S++){
      int v=__builtin_ctz(S),R=S&~(1<<v);
      cut[S]=cut[R]+__builtin_popcount(adj[v])-2*__builtin_popcount(adj[v]&R);
      int mn=1<<30,mx=-1;
      for(int T=S;T;T&=T-1){int w=__builtin_ctz(T);int P=S&~(1<<w);
        if(fmin[P]<mn)mn=fmin[P]; if(fmax[P]>mx)mx=fmax[P];}
      fmin[S]=mn+cut[S]; fmax[S]=mx+cut[S];
    }
    printf("%d %d\n",fmin[N-1],fmax[N-1]); // cut(full)=0
    fflush(stdout);
  }
  return 0;
}
