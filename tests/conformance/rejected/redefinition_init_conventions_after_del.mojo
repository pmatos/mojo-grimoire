struct S(Movable):
    var x: Int

    def __del__(deinit self):
        pass

    def __init__(out self, mut a: Int):
        self.x = a

    def __init__(out self, a: Int):
        self.x = a

def main():
    print(1)
