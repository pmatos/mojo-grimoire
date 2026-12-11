struct P(Movable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

    def __del__(deinit self):
        print("del", self.x)


def main():
    var a = [P(1), P(2)]
    var b = [P(3)]
    var c = a^.concat(b^)
    print(len(c), c[2].x)
    print("end")
