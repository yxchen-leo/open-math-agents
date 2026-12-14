// Check strict convexity in the exceptional neighbourhood.
#include "interval.h"
struct J {
    I v,d[3]{},h[3][3]{};
    J():v(0){}
    J(double x):v(x){}
    J(I x):v(x){}
    J(I x,int i):v(x){d[i]=1;}
};
J operator+(const J &a,const J &b){
    J r(a.v+b.v);
    for(int i=0;i<3;i++){
        r.d[i]=a.d[i]+b.d[i];
        for(int j=0;j<3;j++)r.h[i][j]=a.h[i][j]+b.h[i][j];
    }
    return r;
}
J operator-(const J &a,const J &b){
    J r(a.v-b.v);
    for(int i=0;i<3;i++){
        r.d[i]=a.d[i]-b.d[i];
        for(int j=0;j<3;j++)r.h[i][j]=a.h[i][j]-b.h[i][j];
    }
    return r;
}
J operator*(const J &a,const J &b){
    J r(a.v*b.v);
    for(int i=0;i<3;i++){
        r.d[i]=a.d[i]*b.v+a.v*b.d[i];
        for(int j=0;j<3;j++)
            r.h[i][j]=a.h[i][j]*b.v+a.v*b.h[i][j]+a.d[i]*b.d[j]+a.d[j]*b.d[i];
    }
    return r;
}
J compose(const J &a,I v,I d,I h){
    J r(v);
    for(int i=0;i<3;i++){
        r.d[i]=a.d[i]*d;
        for(int j=0;j<3;j++)r.h[i][j]=a.h[i][j]*d+a.d[i]*a.d[j]*h;
    }
    return r;
}
J ExpJ(const J &a){I e=Exp(a.v);return compose(a,e,e,e);}
J invJ(const J &a){I f=rec(a.v);return compose(a,f,-sq(f),2*sq(f)*f);}
J gJ(const J &c,const J &x){
    CHECK(c.v.norm()<.00021 && x.v.norm()<3);
    J t=c*x,s=0;
    for(int n=9;n>=0;--n)s=J(near(1./(n+2)))-s*t;
    J r=(0-x)*x*s;
    I e(-1e-18,1e-18);
    r.v=r.v+e;
    for(int i=0;i<3;i++){
        CHECK(x.d[i].norm()<=1);
        r.d[i]=r.d[i]+e;
        for(int j=0;j<3;j++){
            CHECK(x.h[i][j].norm()<1e-8);
            r.h[i][j]=r.h[i][j]+e;
        }
    }
    return r;
}
struct Study{
    J a,b,c,m;
    Study(I x,I y,I z):a(x,0),b(y,1),c(z,2),m(1-a*a-b*b){}
    J Z(const J &x)const{return (b-a)*x+m*gJ(c,x);}
    J p(const J &x)const{return (1+a*x)*(1-b*x)*ExpJ(Z(x));}
    J integrate()const{
        J s;
        for(int i=0;i<2;i++){
            I L=rec(i==0?a.v:b.v);
            CHECK(L.h<2.5);
            I M=(i==0?-L:L);
            // Boundary contribution to the second derivative at a moving zero.
            I opposite=i==0?b.v:a.v;
            I impulse=(1+opposite*L)*Exp(Z(J(M)).v)*L*sq(L);
            s.h[i][i]=s.h[i][i]+impulse;
            const int N=32;
            for(int j=0;j<N;j++)for(int k=0;k<5;k++){
                I point=M*((2*j+1)+node(k))/(2.*N);
                I w=weight(k)*L/(2.*N);
                s=s+J(w)*p(J(point));  // differentiate at fixed abscissa
            }
        }
        I err(-1e-7,1e-7);
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)s.h[i][j]=s.h[i][j]+err;
        return s; // only its Hessian is used
    }
    bool test()const{
        J s(I(.4166511195624902,.4166511195624906));
        J t(I(1.63843000689521,1.63843000689525));
        J rho(I(.895530951209084,.895530951209087));
        J A(near(.1)),B(near(.6)),C(near(.43));
        J l=t+A*(a-s)+B*(b-s)-C*c;
        J r=t+B*(a-s)+A*(b-s)+C*c;
        CHECK(l.v.l>1.6 && r.v.l>1.6 && l.v.h<1.7 && r.v.h<1.7);
        J u=p(0-l),v=p(r);
        I q=mx(u.v.h,v.v.h);
        CHECK(q.h<.24);
        I K=(l.v+r.v)*(1-sq(q)/((1-q)*(near(.58)-q)));
        CHECK(K.l>0 && (1.25/K).h<dn(.55));
        J U=invJ(1-u),V=invJ(1-v);
        J F=2*rho*integrate()-l*U-r*V-J(near(.55))*(U-V)*(U-V);
        const auto &H=F.h;
        I x=H[0][0],y=H[1][1],z=H[2][2],h=H[0][1],g=H[0][2],f=H[1][2];
        I d=x*y-sq(h);
        I det=z*d+2*h*g*f-x*sq(f)-y*sq(g);
        if(x.l>0 && d.l>0 && det.l>0){
            for(int i=0;i<3;i++){
                for(int j=0;j<3;j++)printf(" [% .8g,% .8g]",H[i][j].l,H[i][j].h);
                printf("\n");
            }
            printf("minor lower bounds (rounded) %.6g %.6g %.6g\n",x.l,d.l,det.l);
        }
        return x.l>0 && d.l>0 && det.l>0;
    }
};
int tests=0,ok=0;
void prove(I x,I y,I z,int d){
    tests++;
    if(Study(x,y,z).test()){ok++;return;}
    CHECK(d<12);
    I *a=d%3==0?&x:(d%3==1?&y:&z);
    double r=a->h; a->h=a->mid();
    prove(x,y,z,d+1);
    a->l=a->h; a->h=r;
    prove(x,y,z,d+1);
}
int main(){
    startup();
    I x(dn(.41645),up(.41685));
    prove(x,x,I(0,up(.0002)),0);
    printf("PASS local Hessian: %d tests, %d leaves\n",tests,ok);
}
