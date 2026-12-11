def never_taken() -> Bool:
    return False


@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(k: Int, tag: Int) -> List[D]:
    var r = List[D]()
    var i = 0
    while i < k:
        if never_taken(): continue
        r.append(D(tag + i))
        i += 1
    return r^


def main():
    var xs: List[Int] = [1]
    if xs^:
        print("in")
    print(len(xs))
    var x = 0
    print(xs^ and x)
    var y = 1
    print(y and xs^)
    var b = True
    print(b and xs^)
    while not xs^:
        print("no")
    var r = not xs^
    print(r, len(xs))
    var a = mk(1, 10)
    print(not a^)
    print(len(a))
    var c = mk(1, 20)
    print(c^ and y)
    print(len(c))
    var d = mk(1, 30)
    if d^:
        print("d")
    print(len(d))
    print("end")
