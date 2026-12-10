@fieldwise_init
struct P(TrivialRegisterPassable, Copyable):
    var v: Int

@fieldwise_init
struct S(Copyable):
    var v: Int

@fieldwise_init
struct T(Copyable):
    var v: Int

def f(out q: List[Int]):
    q = [1]

def f(out r: S):
    r = S(2)

def main():
    print(1)
