def main():
    var o: Optional[List[Int]] = None
    print(len(o.or_else([1, 2])))
