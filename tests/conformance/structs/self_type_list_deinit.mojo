struct Node(Movable):
    var children: List[Self]

    def __init__(out self):
        self.children = List[Self]()

    def __deinit__(deinit self):
        pass


def main():
    var n = Node()
    print(len(n.children))
