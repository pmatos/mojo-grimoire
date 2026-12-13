struct Node(Movable):
    var children: List[Self]

    def __init__(out self):
        self.children = List[Self]()


def main():
    var n = Node()
    print(len(n.children))
