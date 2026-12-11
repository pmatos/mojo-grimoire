@fieldwise_init
struct Holder(Movable):
    var n: Int
    var a: Array[Int, 2]


def main():
    var h = Holder(1, [1, 2])
    ref r = h^.a[0]
    ref q = r
    q = 7
    print(h.a[0])
