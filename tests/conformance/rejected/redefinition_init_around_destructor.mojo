struct S(Movable):
    var x: Int

    def __init__(out self, a: Int):
        self.x = a

    def __deinit__(deinit self):
        pass

    def __init__(out self, b: Int):
        self.x = b

def main():
    print(1)
