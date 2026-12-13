@fieldwise_init
struct Tree(Movable):
    var children: List[Self]

    def __init__(out self, var children: List[Tree]):
        self.children = children^

    def __init__(out self):
        self.children = List[Self]()

    def __deinit__(deinit self):
        pass


def main():
    print(1)
