struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var a = C(1)
    var i = 0
    while i < 2:
        print("loop", a.id, i)
        i += 1
    print("end")
