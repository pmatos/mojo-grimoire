@fieldwise_init
struct S(Copyable, Movable):
    var n: Int

def main():
    var s = (S)(1)
    print(s.n)
