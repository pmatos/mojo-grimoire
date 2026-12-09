struct A(Movable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

    def __del__(deinit self):
        print(self.x)

def main():
    var a = A(3)
    print(a.x)
    print(1)
