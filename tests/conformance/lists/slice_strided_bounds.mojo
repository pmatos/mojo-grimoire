def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs[::1], xs[0::1], xs[:2:1], xs[0:2:1])
    print(xs[::2], xs[::-1], xs[5:0:-1], xs[-2::1], xs[0:10:2])
    print(xs[-10::-1], xs[2:0:1], xs[10::-1], xs[1:-1:1], xs[:0:-1])
    print(xs[-1::-1], xs[:-10:-1], xs[None:None:2], xs[0:3:0], xs[::0])
    print(xs[0:3:9223372036854775807], xs[::-9223372036854775807])
    var k = -9223372036854775807 - 1
    print(xs[::k], xs[k:-k:1])
    var empty = List[Int]()
    print(empty[::1], empty[::-1])
