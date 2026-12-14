def grow(mut items: List[Int]) -> Int:
    items.append(6)
    return len(items)


def main():
    var items: List[Int] = [0, 3]
    for i in range(items[0], grow(items)):
        print(i)
