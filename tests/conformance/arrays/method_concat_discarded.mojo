struct P(Movable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

    def __del__(deinit self):
        print("del", self.x)


def main():
    var a = [P(1)]
    _ = a^.concat([P(2)])
    print("between")
    var b = [P(3)]
    b^.concat([P(4)])
    print("end")
