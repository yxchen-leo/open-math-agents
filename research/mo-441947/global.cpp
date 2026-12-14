// Certificate for the complement of the local box. See Proof.md.
// Build with clang++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math global.cpp
#include "interval.h"
extern "C" double log(double);
extern "C" double exp(double);
extern "C" double sqrt(double);
extern "C" int atoi(const char*);
constexpr double RLO=0.8955309512089;
struct Box {
    double a[2],b[2],c[2];
    double mid(int i)const{
        const double *p=i==0?a:(i==1?b:c);
        return (p[0]+p[1])*.5;
    }
    double wid(int i)const{
        const double *p=i==0?a:(i==1?b:c);
        return p[1]-p[0];
    }
    double size()const{return mx(wid(0),mx(wid(1),wid(2)));}
};
struct Cuts {double l,r;};
// ----------------- NONRIGOROUS choice of witnesses ONLY ----------------
// The verifier accepts arbitrary positive dyadic cuts, subject to its tests.
struct Search {
    double a,b,c,m,el,er;
    double f(double x)const{
        double t=c*x;
        if(1+a*x<=0 || 1-b*x<=0 || 1+t<=0)return 0;
        double g=absd(t)>.001?(log(1+t)-t)/(c*c):
            -x*x*(.5-t*(1./3-t*(.25-t*(.2-t/6))));
        return (1+a*x)*(1-b*x)*exp((b-a)*x+m*g);
    }
    struct P {double l,r,s;};
    P obj(double l,double r)const{
        l=mn(el,mx(l,.6));r=mn(er,mx(r,.6));
        double u=f(-l),v=f(r),q=mx(u,v);
        if(q>.356)return {l,r,20+q+.1*(u+v)};
        double U=1/(1-u),V=1/(1-v);
        double K=(l+r)*(1-q*q/((1-q)*(.58-q)));
        return {l,r,l*U+r*V+1.25*(U-V)*(U-V)/K};
    }
    Cuts choose(const Box &D){
        a=D.mid(0); b=D.mid(1); c=D.mid(2);
        m=mx(0,1-a*a-b*b);
        el=1/mx(.2,a); er=1/mx(.2,b);
        double l=mn(el,1.63843+.09*(a-.41665)+.61*(b-.41665)-.43*c);
        double r=mn(er,1.63843+.61*(a-.41665)+.09*(b-.41665)+.43*c);
        while(f(-l)>.30 && l<el)l=mn(l+.07,el);
        while(f(r)>.30 && r<er)r=mn(r+.07,er);
        double s=mx(.00005,mn(.09,D.size()+.4*(absd(a-.41665)+absd(b-.41665)+c)));
        P x=obj(l,r),y=obj(l-s,r),z=obj(l,r-s);
        for(int it=0;it<65;it++){
            if(y.s<x.s){P w=x;x=y;y=w;}
            if(z.s<x.s){P w=x;x=z;z=w;}
            if(z.s<y.s){P w=y;y=z;z=w;}
            if(z.s-x.s<1e-15)break;
            double L=.5*(x.l+y.l),R=.5*(x.r+y.r);
            P w=obj(2*L-z.l,2*R-z.r);
            if(w.s<x.s){
                P v=obj(3*L-2*z.l,3*R-2*z.r);
                z=v.s<w.s?v:w;
            }else if(w.s<y.s)z=w;
            else{
                if(w.s<z.s)z=w;
                w=obj(.5*(z.l+L),.5*(z.r+R));
                if(w.s<z.s)z=w;
                else{z=obj((x.l+z.l)/2,(x.r+z.r)/2);y=obj(L,R);}
            }
        }
        // If clipping was chosen, test the outer endpoint of the whole box.
        if(x.l>=el-1e-8 && D.a[0]>.45)x.l=(1+1e-12)/D.a[0];
        if(x.r>=er-1e-8 && D.b[0]>.45)x.r=(1+1e-12)/D.b[0];
        return {x.l,x.r};
    }
};
// ---------------------- VERIFICATION STARTS HERE ------------------------
struct Corner { I v[2][2][2]; };
// If B and Y have multi-affine majorants, B>=0, Y>=0, multiply the
// majorants and enclose the one quadratic by its corrected chord.
inline void product(I B0,I B1,I &Y0,I &Y1) {
    I e=pos((B0-B1)*(Y1-Y0))*.25;
    Y0=B0*Y0+e; Y1=B1*Y1+e;
}
bool cut(const Box &D,double t,Corner &U,double &q){
    I x=t;
    I C[2]={pos(1+D.a[0]*x),pos(1+D.a[1]*x)};
    I E[2]={pos(1-D.b[0]*x),pos(1-D.b[1]*x)};
    bool zero=(t<0?(1+D.a[0]*x).h<=0:(1-D.b[0]*x).h<=0);
    if(zero)return true;
    double c=t<0?D.c[0]:D.c[1];
    if((1+c*x).l<1e-7)return false;
    I g=G(c,x),d=Gc(c,x);
    for(int k=0;k<2;k++){
        I ge=g+d*(I(D.c[k])-c);
        if(ge.h>=0)return false;
        for(int i=0;i<2;i++)for(int j=0;j<2;j++) {
            I a=D.a[i],b=D.b[j];
            I Z=(b-a)*x+(1-sq(a)-sq(b))*ge;
            if(Z.h>20)return false;
            U.v[i][j][k]=Exp(Z);
        }
        for(int j=0;j<2;j++)product(C[0],C[1],U.v[0][j][k],U.v[1][j][k]);
        for(int i=0;i<2;i++)product(E[0],E[1],U.v[i][0][k],U.v[i][1][k]);
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)
            q=mx(q,U.v[i][j][k].h);
    }
    return true;
}
bool area(const Box &D,Cuts w,Corner &A){
    CHECK(w.l>.1 && w.r>.1 && w.l<=6 && w.r<=6);
    double q=0;
    Corner U{},V{};
    if(!cut(D,-w.l,U,q) || !cut(D,w.r,V,q) || q>=.367)return false;
    I l=w.l,r=w.r,m=q;
    I K=(l+r)*(1-sq(m)/((1-m)*(near(.58)-m)));
    if(K.l<=0)return false;
    I P=1.25/K;
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++){
        I u=rec(1-U.v[i][j][k].h*I(1)), v=rec(1-V.v[i][j][k].h*I(1));
        // Convex on [1,u] x [1,v]. Need no monotonicity assertion.
        double S=mx((l*u+r*v+P*sq(u-v)).h,(l*u+r+P*sq(u-1)).h);
        S=mx(S,(l+r*v+P*sq(v-1)).h);
        A.v[i][j][k]=mx(S,(l+r).h);
    }
    return true;
}

long long panels=0;
struct Integral {
    const Box &D;
    Corner S{};
    double error=0;
    I a,b,c,M;
    double a0,b0,ha,hb,goal;
    explicit Integral(const Box &B):D(B){
        a={D.a[0],D.a[1]};b={D.b[0],D.b[1]};c={D.c[0],D.c[1]};
        M=pos(1-sq(a)-sq(b));
        a0=D.mid(0);b0=D.mid(1);
        ha=sq(a-a0).h;hb=sq(b-b0).h;
        goal=.018*D.size()*D.size();
    }
    // Upper bound for |p^(10)|/10!. Derivatives are in x. Curvature of Z
    // is -M/(1+cx)^2. All arrays store Taylor (factorial-scaled) bounds.
    double tenth(I x)const{
        I T=1+c*x;
        CHECK(T.l>0);
        I z[11],e[11];
        z[1]=(b-a-M*x/T).norm();
        I basis=M.h/sq(I(T.l)),factor=c.h/I(T.l);
        for(int j=2;j<=10;j++){
            z[j]=basis/double(j-1);
            basis=basis*factor;
        }  // z[j] bounds j |Z^(j)|/j!
        double u=x.l>=0?x.l:(x.h<=0?x.h:0);
        I r=G(c.h,I(u));
        // g(c,x) increases with c on x>=0 and decreases on x<=0.
        if(u<0)r=G(c.l,I(u));
        e[0]=Exp(I(((b-a)*x).h)+(M*r).h).h;
        for(int j=1;j<=10;j++) {
            I v;
            for(int k=1;k<=j;k++)v=v+z[k]*e[j-k];
            e[j]=v/double(j);
        }
        I B=(1+a*x)*(1-b*x);
        return (B.norm()*e[10]+(a-b-2*a*b*x).norm()*e[9]+(a*b).h*e[8]).h;
    }
    void point(I x,I weight){
        I m0=1-sq(I(a0))-sq(I(b0));
        I g[2]={G(c.l,x),G(c.h,x)};
        I Z[2];
        for(int k=0;k<2;k++)Z[k]=(I(b0)-a0)*x+m0*g[k];
        // Any reference value gives a supporting tangent to the exponential.
        double ref=mn(12,mx(-80,(Z[0].mid()+Z[1].mid())*.5));
        I V=weight*Exp(I(ref));
        I L[2]={1+a.l*x,1+a.h*x},R[2]={1-b.l*x,1-b.h*x};
        for(int k=0;k<2;k++) {
            I Za=-x-2*a0*g[k],Zb=x-2*b0*g[k];
            I ca=ha*pos(x*Za),cb=hb*pos(-x*Zb);
            for(int i=0;i<2;i++) {
                I w=1+(Z[k]-ref)+Za*(I(D.a[i])-a0);
                for(int j=0;j<2;j++) {
                    I Y=w+Zb*(I(D.b[j])-b0);
                    I B=L[i]*R[j];
                    I P=B*Y-ca*R[j]-cb*L[i];
                    S.v[i][j][k]=S.v[i][j][k]+V*P;
                }
            }
        }
    }
    void panel(double l,double r,int depth) {
        CHECK(depth<35 && r>l);
        I len=I(r)-l;
        double E=(power(len,11)*tenth(I(l,r))/698544.).h; // 11*252^2
        if(E>goal*(r-l)){
            double mid=(l+r)*.5;
            panel(l,mid,depth+1);panel(mid,r,depth+1);return;
        }
        panels++; error=up(error+E);
        I z=(I(l)+r)*.5,w=len*.5;
        for(int i=0;i<5;i++)point(z+w*node(i),w*weight(i));
    }
    void integrate() {
        // Only common subintervals of the lobes are used. Drop the rest.
        double L=mn(10,1/mx(.05,a.h)),R=mn(10,1/mx(.05,b.h));
        L=mn(L,(1-mn(.06,.4*D.size()))/mx(.05,c.h));
        L*=1-1e-12; R*=1-1e-12;
        CHECK(L>.5 && R>.5 && (a*I(L)).h<1 && (b*I(R)).h<1 && (c*I(L)).h<1);
        panel(-L,0,0);panel(0,R,0);
    }
};
double margin=100,debug_margin=-100;
bool prove(const Box &D) {
    Search s{};
    Cuts w=s.choose(D);
    Corner A{};
    debug_margin=-100;
    if(!area(D,w,A))return false;
    Integral J(D);
    J.integrate();
    double g=100;
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++){
        I y=J.S.v[i][j][k]-J.error;
        double f=(2*near(RLO)*y-A.v[i][j][k]).l;
        if(y.l<=0)return false;
        g=mn(g,f);
    }
    debug_margin=g;
    if(g<=0)return false;
    margin=mn(margin,g);return true;
}

long long calls=0,done=0,empty=0,local=0;
int deepest=0;
int hist[100]{};
bool central(const Box &D) {
    return D.a[0]>=.41645 && D.b[0]>=.41645 &&
           D.a[1]<=.41685 && D.b[1]<=.41685 && D.c[1]<=.0002;
}
void show(Box D,double f) {
    printf("box %.15g .. %.15g, %.15g .. %.15g, %.15g .. %.15g; gap %.8g\n",
           D.a[0],D.a[1],D.b[0],D.b[1],D.c[0],D.c[1],f);
}
void search(Box D,int dep) {
    calls++;
    if(calls%100000==0){
        printf("%lld boxes, %lld verified, %lld panels, max depth %d\n",calls,done,panels,deepest);
        show(D,margin);
    }
    if(dep>deepest)deepest=dep;
    if(D.c[0]>D.a[1] || (sq(I(D.a[0]))+sq(I(D.b[0]))).l>1){empty++;return;}
    D.c[1]=mn(D.a[1],D.c[1]);D.a[0]=mx(D.c[0],D.a[0]);
    if(central(D)){local++;return;}
    double size=D.size();
    if(size<=.125 && prove(D)){done++;hist[dep]++;return;}
    if(dep>=95 || size<1e-9){
        show(D,debug_margin);
        printf("FAILED; calls %lld done %lld\n",calls,done);exit(1);
    }
    double u=D.wid(0),v=D.wid(1),w=D.wid(2);
    int k=u>=v && u>=w?0:(v>=w?1:2);
    double p=D.mid(k);
    Box Y=D;
    (k==0?D.a:k==1?D.b:D.c)[1]=p;
    (k==0?Y.a:k==1?Y.b:Y.c)[0]=p;
    search(D,dep+1);search(Y,dep+1);
}
int main(int argc,char**argv){
    startup();
    // Optional shards split the a interval. No arguments verifies it all.
    int k=argc>=2?atoi(argv[1]):0,n=argc>=3?atoi(argv[2]):1;
    CHECK(0<=k && k<n && n<=256 && (n&(n-1))==0);
    search(Box{{double(k)/n,double(k+1)/n},{0,1},{0,1}},0);
    for(int i=0;i<100;i++)if(hist[i])printf(" %d:%d",i,hist[i]);
    printf("\nPASS [%d/%d,%d/%d] calls=%lld certified=%lld outside=%lld local=%lld panels=%lld deepest=%d minimum certified margin (rounded) %.10g\n",
           k,n,k+1,n,calls,done,empty,local,panels,deepest,dn(margin));
}
