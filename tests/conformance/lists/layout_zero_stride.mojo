@fieldwise_init
struct Empty(Movable):
    pass


def main():
    var words: List[Array[Int, 0]] = [[], []]
    var items: List[Empty] = [Empty(), Empty(), Empty()]
    print(len(words), len(items))
    words.append([])
    items.pop()
    print(len(words), len(items))
