@fieldwise_init
struct S(Copyable):
    var v: Int

@fieldwise_init
struct T(Copyable):
    var v: Int

def f(x: Int) -> T:
    return T(1)

def f(x: Int, out r: S):
    r = S(2)

def f(x: Bool) -> Int:
    return 3

def main():
    print(f(True))
