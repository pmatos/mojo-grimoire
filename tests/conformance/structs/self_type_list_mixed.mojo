struct Node(Movable):
    var children: List[Array[Self, 1]]

    def __init__(out self):
        self.children = List[Array[Self, 1]]()

    def __deinit__(deinit self):
        pass


def main():
    var n = Node()
    print(len(n.children))
