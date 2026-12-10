@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(out r: S):
    r = S(1)
def f(x: Int, out r: S):
    r = S(2)
def main():
    var a = f()
    var b = f(3)
    print(a.x, b.x)
