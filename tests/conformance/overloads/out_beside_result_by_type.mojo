@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(x: Int) -> S:
    return S(1)
def f(x: Bool, out r: S):
    r = S(2)
def main():
    var a = f(1)
    var b = f(True)
    print(a.x, b.x)
