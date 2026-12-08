@fieldwise_init
struct R(Copyable):
    var x: Int
def g(b: R) -> Int:
    return b.x
def f(mut a: R) -> Int:
    return g(a^)
def main():
    var r = R(1)
    print(f(r))
