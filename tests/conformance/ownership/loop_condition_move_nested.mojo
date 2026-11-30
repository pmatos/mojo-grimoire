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


def main():
    var a = Res(1, True)
    var i = 0
    while i < 2:
        var j = 0
        while check(a^):
            a = Res(10 + j, j < 1)
            j += 1
        a = Res(20 + i, True)
        i += 1
    print(i)
