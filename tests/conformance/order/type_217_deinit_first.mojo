struct R(TrivialRegisterPassable):
    def __deinit__(deinit self):
        print("bye")

    var xs: List[Int]

    def __init__(out self):
        self.xs = List[Int]()

def main():
    print(1)
