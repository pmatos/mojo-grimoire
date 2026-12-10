@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(x: Int) -> Int:
    return 1
def f(x: Int, out r: Int):
    r = 2
def main():
    print(1)
