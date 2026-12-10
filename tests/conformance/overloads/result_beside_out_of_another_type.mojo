@fieldwise_init
struct P(TrivialRegisterPassable, Copyable):
    var v: Int

@fieldwise_init
struct S(Copyable):
    var v: Int

@fieldwise_init
struct T(Copyable):
    var v: Int

def f() -> T:
    return T(1)

def f(out r: S):
    r = S(2)

def main():
    print(1)
