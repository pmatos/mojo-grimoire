@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct Pair(Movable):
    var r: Res
    var k: Int

    def take_plus(var self, n: Int) -> Int:
        print("take", self.k)
        return self.k + n


def pick(flag: Bool) -> Bool:
    print("left", flag)
    return flag


def main():
    var a = Pair(Res(1), 7)
    var c = pick(True)
    var b = c or a^.take_plus(0) > 0
    print(b)
    var d = Pair(Res(2), 8)
    if pick(False) and d^.take_plus(1) > 0:
        print("then")
    else:
        print("else")
    print("after")
