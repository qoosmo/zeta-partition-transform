\\ 80-decimal-digit formal series and exact ideal arithmetic.
prec=getenv("PPZ_PREC"); if(type(prec)=="t_STR",default(realprecision,eval(prec)),default(realprecision,80));
default(seriesprecision,67);
N=64; M=512;
g=-2*zeta(x+O(x^(N+2)))+O(x^(N+1));
c=log(g);
for(n=1,N,print("C,",n,",",polcoef(c,n),",",polcoef(g,n)));
G=g;
for(j=1,3,{ H=1+O(x^(N+1)); for(k=1,N,H*=subst(G,x,x^k)); G=H; L=log(G); for(n=1,N,print("G,",j,",",n,",",polcoef(L,n),",",polcoef(G,n))) });
pols=[x^2+1,x^2-x-1,x^3-x-1,x^4-x+1];
for(i=1,#pols,{ K=nfinit(pols[i]); A=dirzetak(K,M); print("F,",i,",",poldegree(pols[i])); for(n=1,M,print("I,",i,",",n,",",A[n])); forprime(p=2,M,P=idealprimedec(K,p); for(j=1,#P,print("P,",i,",",p,",",P[j].f,",",P[j].e))); H=1+O(x^(N+1)); for(k=1,N,H*=subst(g,x,x^k)^A[k]); L=log(H); for(n=1,N,print("W,",i,",",n,",",polcoef(L,n),",",polcoef(H,n))) });
print("END");
quit;
