@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def __deinit__(deinit self):
        print("drop", self.id)


def check(var r: Res) -> Bool:
    print("check", r.id)
    return r.go


def pick(flag: Bool) -> Bool:
    print("left", flag)
    return flag


def main():
    var a = Res(1, True)
    var b = pick(False) and check(a^)
    print(b)
    var c = Res(2, False)
    if pick(True) or check(c^):
        print("then")
    var d = Res(3, True)
    print(pick(True) and check(d^))
    print("after")
