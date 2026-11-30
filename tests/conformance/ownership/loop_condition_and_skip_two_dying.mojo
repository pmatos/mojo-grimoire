@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def take(var self) -> Bool:
        print("take", self.id)
        return self.go

    def __deinit__(deinit self):
        print("drop", self.id)


def check(var r: Res) -> Bool:
    print("check", r.id)
    return r.go


def peek(r: Res) -> Bool:
    print("peek", r.id)
    return r.go


def main():
    var a = Res(1, True)
    var b = Res(100, True)
    var i = 0
    while i < 2 and check(a^):
        a = Res(10 + i, True)
        var q = peek(b)
        i += 1
    print("after", i)
