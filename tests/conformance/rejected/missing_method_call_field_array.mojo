@fieldwise_init
struct S(Movable):
    var x: Array[Int, 2]

def main():
    var s = S([1, 2])
    print(s.x())
