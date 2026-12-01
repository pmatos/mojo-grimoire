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


def left(var p: Res):
    print(p < Res(5))
    print("after left")


def right(var p: Res):
    print(Res(6) < p)
    print("after right")


def moved(var p: Res):
    print(p^ < Res(7))
    print("after moved")


def main():
    left(Res(1))
    right(Res(2))
    moved(Res(3))
    var l = Res(4)
    print(l < Res(8))
    print("end")
