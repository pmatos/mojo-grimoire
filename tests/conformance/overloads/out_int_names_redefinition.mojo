@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(out r: Int):
    r = 1
def f(out q: Int):
    q = 2
def main():
    print(1)
