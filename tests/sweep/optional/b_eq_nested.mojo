def main():
    var o: Optional[Tuple[Int, Bool]] = (1, True)
    var p: Optional[Tuple[Int, Bool]] = (1, False)
    print(o == p, o == o)
