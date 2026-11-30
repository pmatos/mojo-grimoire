struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __lt__(self, other: Res) -> Bool:
        print("lt", self.id, other.id)
        return self.id < other.id

    def __add__(self, other: Res) -> Res:
        print("add", self.id, other.id)
        return Res(self.id + other.id)

    def show(self, other: Res) -> Bool:
        print("show", self.id, other.id)
        return True

    def __deinit__(deinit self):
        print("drop", self.id)


def reassigned(var p: Res):
    p = Res(3)
    print(p < Res(5))
    print("after reassigned")


def moved_back(var p: Res):
    var l = p^
    p = l^
    print(p < Res(6))
    print("after moved_back")


def moved_out(var p: Res):
    var l = p^
    print(l < Res(7))
    print("after moved_out")


def main():
    reassigned(Res(1))
    moved_back(Res(2))
    moved_out(Res(4))
    print("end")
