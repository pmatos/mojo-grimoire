@fieldwise_init
struct S(Copyable):
    var x: Int

def main():
    var xs = [S(1), S(2)]
    print(xs[1].x())
