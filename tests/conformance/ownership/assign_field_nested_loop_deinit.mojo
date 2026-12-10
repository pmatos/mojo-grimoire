struct D(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("deinit D", self.id)


struct H(Movable):
    var x: D
    var y: D

    def __init__(out self, var x: D, var y: D):
        self.x = x^
        self.y = y^

    def __deinit__(deinit self):
        print("deinit H", self.x.id, self.y.id)


def main():
    var h = H(D(1), D(2))
    var i = 0
    while i < 2:
        var j = 0
        while j < 2:
            h.x = D(10 + i * 2 + j)
            j += 1
        i += 1
    print("end", h.x.id)
