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
    var a = Res(1, False)
    var i = 0
    while i < 3 or check(a^):
        print("body", i)
        if i == 1:
            print("ret")
            return
        a = Res(10 + i, False)
        i += 1
    print("after", i)
