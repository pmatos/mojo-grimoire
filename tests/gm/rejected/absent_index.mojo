def last_index(size: Int) -> Optional[Int]:
    if size == 0:
        return None
    return size - 1


def main():
    var queue: List[Int] = [8, 5]
    var position: Int = last_index(len(queue))
    print(queue[position])
