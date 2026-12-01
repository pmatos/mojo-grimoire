struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct Box:
    var a: Res

    def __init__(out self, var a: Res):
        self.a = a^

    def __getitem__(self, k: Res) -> Int:
        print("get", k.id)
        return self.a.id + k.id

    def __setitem__(mut self, k: Res, v: Int):
        pass

    def __deinit__(deinit self):
        print("drop box")


def read(var b: Box):
    print(b[Res(5)] + 1)
    print("after read")


def main():
    read(Box(Res(1)))
    print("end")
