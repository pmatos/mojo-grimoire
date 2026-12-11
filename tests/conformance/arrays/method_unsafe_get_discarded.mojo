struct P(Movable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

    def __del__(deinit self):
        print("drop", self.x)

def main():
    var a = [P(1), P(2)]
    a.unsafe_get(0)
    print("still there", a[0].x)
