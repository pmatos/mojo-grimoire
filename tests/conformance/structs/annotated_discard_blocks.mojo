struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del M", self.n)


def main():
    var i = 0
    while i < 3:
        if i == 1:
            var _: M = M(i)
            print("one")
        else:
            _: M = M(i + 10)
        i += 1
    var l: List[M] = [M(20), M(21)]
    _: M = l[0]
    var _: M = l[1]
    print(len(l))
    _: List[M] = [M(30), M(31)]
    print("end")
