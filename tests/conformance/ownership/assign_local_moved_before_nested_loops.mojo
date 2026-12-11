struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


def take(var c: C) -> C:
    print("took", c.id)
    return C(c.id + 1)


def main():
    var x = C(1)
    var t = take(x^)
    var i = 0
    while i < 2:
        var j = 0
        while j < 2:
            x = C(620 + j)
            j += 1
        i += 1
    x = C(699)
    print("after", x.id, t.id)
