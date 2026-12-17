@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


struct Two(Movable):
    var a: Res
    var b: Res

    def __init__(out self, var a: Res, var b: Res):
        self.a = a^
        self.b = b^


def main():
    var t: Two      # Two has fields a and b, each a Res that prints on drop
    t.a = Res(1)
    print(t.a.id)
